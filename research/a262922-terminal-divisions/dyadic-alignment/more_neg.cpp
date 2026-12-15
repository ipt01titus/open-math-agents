#define WINDOW_LIBRARY
#include "scan.cpp"
int main(){
    int R,a,j,L; long kept=0;
    while(cin>>R>>a>>j>>L) if(!j){
        bool ok=false;
        for(int start:{32,120,400}) {
            for(int C=1;C<=128;C++) {
                if((C+R)%2==0 || C%3==0)continue;
                if(dead(R,3*R+C,start,5000,5000)) {
                    cout<<R<<" "<<3*R+C<<" "<<start<<" 5000"<<endl;
                    ok=true;
                    break;
                }
            }
            if(ok)break;
        }
        kept+=ok;
    }
    cerr<<"additional "<<kept<<endl;
}
