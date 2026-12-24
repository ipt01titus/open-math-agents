#pragma once
#include <array>
#include <vector>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <string>

// Independent one-capture verifier for a known enemy inside the home region.
// Upper case is the defender, who plays from the bottom. A '.' outside the
// region means unknown; no friendly piece can occupy such a square.
// Ranks 1-3 plus temporarily guarded squares on rank 4.
// No defender double pawn moves are used.
namespace LastCaptureCheck {
using Mask = std::uint64_t;
struct Grid {
    std::array<char,32> board;
    Grid(){board.fill('.');}
    Mask zone;
    bool local(int x) const {return x>=0 && x<32 && ((zone>>x)&1);}
    static bool ours(char piece){return piece>='A'&&piece<='Z';}
    static bool theirs(char piece){return piece>='a'&&piece<='z';}
    int royal() const {
        for(int i=0;i<32;i++)if(board[i]=='K')return i;
        throw "missing king";
    }
    int guest() const {
        for(int i=0;i<32;i++)if(theirs(board[i]))return i;
        return -1;
    }
    // Paths for enemy attacks and moves may cross unknown cells. Our own
    // moves must be valid even when all unknown intermediate cells are full.
    bool attack(char piece,int a,int b,bool needLocal) const {
        if(a==b)return false;
        int dx=b%8-a%8, dy=b/8-a/8;
        int x=std::abs(dx), y=std::abs(dy);
        switch(piece){
            case 'p':return x==1&&dy==-1;
            case 'P':return x==1&&dy==1;
            case 'K':case 'k':return x<=1&&y<=1;
            case 'N':case 'n':return x*y==2;
            case 'Q':case 'q':if(x&&y&&x!=y)return false;break;
            case 'R':case 'r':if(x&&y)return false;break;
            case 'B':case 'b':if(x!=y)return false;break;
            default:return false;
        }
        int delta=(dx>0)-(dx<0)+8*((dy>0)-(dy<0));
        for(int i=a+delta;i!=b;i+=delta)
            if(local(i)?board[i]!='.':needLocal)return false;
        return true;
    }
    bool guarded(int x) const {
        for(int i=0;i<32;i++)
            if(ours(board[i]) && attack(board[i],i,x,true))return true;
        return false;
    }
    bool safe(Mask emptied=0) const {
        int k=royal();
        for(int i=0;i<64;i++){
            if(!local(i)){
                if((emptied>>i)&1)continue;
                if(attack('q',i,k,false)||attack('n',i,k,false))return false;
            }else if(theirs(board[i]) && attack(board[i],i,k,false))return false;
        }
        return true;
    }
    Grid move(int a,int b,char landed) const {
        Grid next=*this;
        if(local(a))next.board[a]='.';
        next.board[b]=landed;
        return next;
    }
    template<class Predicate>
    bool anyReply(bool captures,bool quiets,bool reversible,Predicate accept,Mask emptied=0) const {
        for(int a=0;a<32;a++){
            char u=board[a];
            if(!ours(u)||(reversible&&u=='P'))continue;
            for(int t=0;t<32;t++){
                char target=board[t];
                if(!local(t)||ours(target)||target=='k')continue;
                bool cap=theirs(target);
                if(!(cap?captures:quiets))continue;
                if(u=='P'&&!cap){if(t!=a+8)continue;}
                else if(!attack(u,a,t,true))continue;
                Grid next=move(a,t,u);
                if(next.safe(emptied)&&accept(next))return true;
            }
        }
        return false;
    }
    // The enemy has just moved. If it made the final capture, it suffices
    // to rule out check or to give a legal evasion. Otherwise require a
    // legal capture, which spends the remaining unit.
    bool boundary(bool took,Mask emptied=0) const {
        if(took&&safe(emptied))return true;
        return anyReply(true,took,false,[](const Grid&){return true;},emptied);
    }
    // Enumerate all landing pieces from unknown squares. We replace source
    // uncertainty by the union of possible types, including underpromotions.
    template<class Predicate>
    bool arrivals(int t,Predicate verify) const {
        bool capture=ours(board[t]);
        if(theirs(board[t]))return true;
        if(board[t]=='K')return safe();
        bool n=false,r=false,b=false,k=false,p=false;
        for(int a=0;a<64;a++)if(!local(a)){
            n |= attack('n',a,t,false);
            r |= attack('r',a,t,false);
            b |= attack('b',a,t,false);
            k |= attack('k',a,t,false);
            p |= (capture?attack('p',a,t,false):a==t+8);
        }
        if(p&&t<8){n=r=b=true;p=false;}
        if(n&&!verify(move(-1,t,'n'),capture))return false;
        if(r&&!verify(move(-1,t,'r'),capture))return false;
        if(b&&!verify(move(-1,t,'b'),capture))return false;
        if((r||b)&&!verify(move(-1,t,'q'),capture))return false;
        if(p&&!verify(move(-1,t,'p'),capture))return false;
        if(k&&!guarded(t)&&!verify(move(-1,t,'k'),capture))return false;
        return true;
    }
    bool externalMoves() const {
        for(int t=0;t<32;t++)if(local(t)){
            if(!arrivals(t,[](const Grid& next,bool capture){return next.boundary(capture);}))return false;
        }
        return true;
    }
    // After the known enemy leaves, one quiet reply brings us to a pair
    // of boards joined by a reversible move. Both must meet every entry.
    bool simpleExit() const {
        return anyReply(false,true,false,[](const Grid& next){
            if(!next.externalMoves())return false;
            return next.anyReply(false,true,true,[](const Grid& back){
                return back.externalMoves();
            });
        });
    }
    bool afterExit() const;
    bool guestMoves(Mask emptied=0) const {
        int a=guest();
        assert(a>=0);
        char kind=board[a];
        bool canExit=false;
        for(int t=0;t<64;t++) {
            bool cap=local(t)&&ours(board[t]);
            if(kind=='p'&&!cap){if(t!=a-8)continue;}
            else if(!attack(kind,a,t,false))continue;
            if(!local(t)){canExit=true;continue;}
            if(board[t]=='K')return false;
            if(kind=='k'&&guarded(t))continue;
            if(kind=='p'&&t<8){
                for(char promote:std::string("qrbn"))
                    if(!move(a,t,promote).boundary(cap,emptied))return false;
            }else if(!move(a,t,kind).boundary(cap,emptied))return false;
        }
        if(!canExit)return true;
        Grid left=*this;left.board[a]='.';
        return left.afterExit();
    }
    // A unique possible source was just vacated. Only use this fact
    // when the same guest moves again on the very next enemy turn.
    Mask source() const {
        int t=guest();
        assert(t>=0);
        if(t<8||board[t]=='p')return 0;
        Mask sources=0;
        for(int i=0;i<64;i++)
            if(!local(i)&&attack(board[t],i,t,false))sources|=Mask(1)<<i;
        return (sources&(sources-1))?0:sources;
    }
    // A non-entering move of another enemy allows a capture of the
    // resident, or a reversible waiting move. In the latter case no
    // freshness information is retained for either position.
    bool retain(Mask fresh=0) const {
        if(!externalMoves())return false;
        if(boundary(false))return guestMoves(fresh);
        if(!guestMoves())return false;
        return anyReply(false,true,true,[](const Grid& next){
            return next.externalMoves()&&next.guestMoves();
        });
    }
    // If a non-king defender can be removed without exposing the
    // king, it can take the nearest enemy on any open line of attack.
    // Thus either the last capture is immediately available or all
    // these guarded squares are empty. This also covers knights/pawns.
    Mask guards() const {
        if(!safe())return 0;
        Mask cells=0;
        for(int a=0;a<32;a++)if(ours(board[a])&&board[a]!='K'){
            Grid removed=*this;removed.board[a]='.';
            if(!removed.safe())continue;
            for(int t=0;t<32;t++)
                if(!local(t)&&attack(board[a],a,t,false))cells|=Mask(1)<<t;
        }
        return cells;
    }
    bool extended() const {
        Mask before=guards();
        if(!before)return false;
        return anyReply(false,true,false,[&](const Grid& next){
            Mask kept=before&next.guards();
            if(!kept)return false;
            Grid plus=next;plus.zone|=kept;
            if(!plus.externalMoves()||!plus.guestMoves())return false;
            if(plus.boundary(false))return true;
            return next.anyReply(false,true,true,[&](const Grid& other){
                if((other.guards()&kept)!=kept)return false;
                Grid more=other;more.zone|=kept;
                return more.externalMoves()&&more.guestMoves();
            });
        });
    }
    bool finish() const {
        if(boundary(false))return true;
        Mask fresh=source();
        return anyReply(false,true,false,[&](const Grid& next){
            return next.retain(fresh);
        })||extended();
    }
    // With no resident, allow an arriving piece on an empty square
    // to start another one-guest calculation. Captures stop the clock.
    bool complete() const {
        for(int t=0;t<32;t++)if(local(t)){
            if(!arrivals(t,[](const Grid& next,bool capture){
                return capture?next.boundary(true):next.finish();
            }))return false;
        }
        return true;
    }
};
// The stack contains obligations for the defender just after an exit.
// Returning to the very same obligation closes a cycle. The depth
// limit bounds proof search only. Exceeding it rejects the branch.
inline std::vector<Grid> stackOfExits;
inline bool Grid::afterExit() const {
    if(simpleExit())return true;
    for(const Grid& prev:stackOfExits)
        if(prev.zone==zone&&prev.board==board)return true;
    if(stackOfExits.size()>=2)return false;
    stackOfExits.push_back(*this);
    bool ok=anyReply(false,true,false,[](const Grid& next){
        if(!next.complete())return false;
        return next.anyReply(false,true,true,[](const Grid& other){
            return other.complete();
        });
    });
    stackOfExits.pop_back();
    return ok;
}
} // namespace LastCaptureCheck

inline bool confirmSoft(const std::string& layout,std::uint64_t area,int target){
    using LastCaptureCheck::Grid;
    if(area>>24||layout.size()<24)return false;
    Grid start;start.zone=area;
    int kings=0;
    for(int t=0;t<24;t++){
        char c=layout[t];
        if(c!='.'&&(!start.local(t)||std::string("PNBRQK").find(c)==std::string::npos))
            return false;
        start.board[t]=c;
        kings+=c=='K';
    }
    if(!start.local(target)||kings!=1||start.board[target]=='K'||!start.safe())return false;
    return start.arrivals(target,[](const Grid& after,bool){return after.finish();});
}
